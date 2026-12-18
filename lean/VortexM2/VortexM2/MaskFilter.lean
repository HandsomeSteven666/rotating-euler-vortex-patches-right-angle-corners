import VortexM2.GroveModels

open Set MeasureTheory Filter
namespace VortexM2.Mask
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

/-- A word has n fields of k bits each. 'spread' replicates a nonnegative
field via one geometric sum, computed by a shift and an exact division. -/
def radix (k : ℕ) := (2:ℕ)^k
def spread (k n : ℕ) : ℕ := ((1 <<< (k*n))-1)/(radix k-1)

theorem spread_eq (hk : 0 < k) (n : ℕ) :
    spread k n = ∑ j ∈ Finset.range n, (radix k)^j := by
  have hr : 1 < radix k := one_lt_pow₀ (by decide) hk.ne'
  have he := geom_sum_mul_of_one_le hr.le n
  rw [spread,Nat.shiftLeft_eq,one_mul,pow_mul,← show radix k = 2^k from rfl,← he]
  exact Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hr)

theorem step (hk : 0 < k) (n : ℕ) : spread k (n+1) = 1+radix k*spread k n := by
  rw [spread_eq hk,spread_eq hk,Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,pow_succ']
  exact add_comm _ _

/-- Every field of x is a submask of q. -/
def Check (k n q x : ℕ) : Prop := x &&& (q*spread k n) = x

theorem Check.pop {q x : ℕ} (hc : Check k (n+1) q x) (hk : 0 < k) (hq : q < radix k) :
    x % radix k ≤ q ∧ Check k n q (x/radix k) := by
  have he : q*spread k (n+1) = q+radix k*(q*spread k n) := by
    rw [step hk]
    ring
  unfold Check at hc ⊢
  rw [he] at hc
  have hl := congrArg (fun z => z % radix k) hc
  have hh := congrArg (fun z => z / radix k) hc
  change (x &&& (q+radix k*(q*spread k n))) % radix k = _ at hl
  change (x &&& (q+radix k*(q*spread k n))) / radix k = _ at hh
  have hp : 0 < radix k := (Nat.zero_le q).trans_lt hq
  unfold radix at hl hh hq hp
  rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq] at hl
  rw [Nat.and_div_two_pow,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hq,zero_add] at hh
  exact ⟨le_trans hl.ge Nat.and_le_right,hh⟩

theorem Check.done {q x : ℕ} (hc : Check k 0 q x) : x = 0 := by
  simpa [Check,spread] using hc.symm

end
end VortexM2.Mask
