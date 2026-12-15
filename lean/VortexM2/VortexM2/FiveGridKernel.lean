import VortexM2.FiveCycle

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def term (n i j : ℕ) : ℤ :=
  let h := digits n
  h.b * sample (n*i) - h.a * sample (n*(2*i)) + h.e * sample (n*j) -
    h.c * (sample (n*(j+i)) + sample (n*(j+48-i)))

def tally (i j : ℕ) : ℤ :=
  -962520*130899*1000*i + 31900*130900*1000*j +
    72900*sample i + 102060*sample j +
    (term 1 i j + term 2 i j + term 3 i j + term 4 i j +
     term 5 i j + term 6 i j + term 7 i j + term 8 i j)

theorem tally_start :
    tally 0 1 ≤ -20000000000000 ∧ tally 1 0 ≤ -285000000000000 ∧
    tally 1 1 ≤ -285000000000000 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem tally_all (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 24) (hj : j ≤ 24) :
    tally i j ≤ -110000000000000 := by
  have h : ∀ k : Fin 24, ∀ l : Fin 25, tally (k.val+1) l.val ≤ -110000000000000 := by
    decide +kernel
  simpa only [Nat.sub_add_cancel hi] using h ⟨i-1,by omega⟩ ⟨j,by omega⟩

theorem weight_sum (n : ℕ) (hn : n ≤ 8) :
    (digits n).a + (digits n).b + 2*(digits n).c + (digits n).e ≤ 4000000 := by
  have h : ∀ n : Fin 9, (digits n).a + (digits n).b + 2*(digits n).c + (digits n).e ≤ 4000000 := by
    decide +kernel
  exact h ⟨n,by omega⟩

#print axioms tally_all

end
end VortexM2.Five
