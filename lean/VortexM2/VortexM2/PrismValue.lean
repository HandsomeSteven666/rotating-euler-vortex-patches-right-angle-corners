import VortexM2.PrismSize

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box Frame Enclosed pp)
local notation "R" => (prec:ℝ)
variable {D S : Box} {i j l h : ℕ} {c q : ℝ}

def loVal (n : ℕ) := ((logNat n:ℝ) - logNat (prec^4) - 4096)/unit
def hiVal (n : ℕ) := ((logNat n:ℝ) - logNat (prec^4) + 4096)/unit

private theorem adjust {w : ℝ} (hv : a ≤ x+y) (hu : x+y ≤ b)
    (ha : -ε ≤ a-u) (hb : b-v ≤ ε) (hx : -ε ≤ x-w ∧ x-w ≤ ε) :
    u-w-2*ε ≤ y ∧ y ≤ v-w+2*ε := by
  constructor <;> linarith only [hv,hu,ha,hb,hx.1,hx.2]

theorem limits (hl : 0 < l) (hh : h < 2^256) (he : R^4*x ∈ Icc (l:ℝ) h) :
    Real.log x ∈ Icc (loVal l) (hiVal h) := by
  have hn : l ≤ h := by exact_mod_cast he.1.trans he.2
  have hp : 0 < x := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity : (0:ℝ)<l) he.1) (by positivity : 0 ≤ R^4)
  have hm := abs_le.mp (log_error hl (hn.trans_lt hh))
  have ht := abs_le.mp (log_error (hl.trans_le hn) hh)
  have hq := abs_le.mp (log_error (n:=prec^4) (by decide) (by decide))
  rw [Nat.cast_pow] at hq
  have hv := Real.log_le_log (by positivity) he.1
  have hu := Real.log_le_log (by positivity) he.2
  rw [Real.log_mul (by positivity) hp.ne'] at hv hu
  unfold loVal hiVal
  simp only [sub_div,add_div,mem_Icc]
  rw [show (4096:ℝ)/unit = 2*(2048/(unit:ℝ)) by ring]
  exact adjust hv hu hm.1 ht.2 hq

theorem span_limit (m i j : ℕ) :
    hiVal (high m i j) - loVal (low m i j) ≤ (span m i j:ℝ)/unit := by
  rw [loVal,hiVal,← sub_div,span]
  refine div_le_div_of_nonneg_right ?_ unit_pos.le
  refine le_trans ?_ (Ridge.le_trunc _ _)
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem norm_limit (hx : x ∈ Icc (loVal (low m i j)) (hiVal (high m i j))) :
    |x| ≤ (norm m i j:ℝ)/unit := by
  rw [norm,Nat.cast_max,abs_le]
  constructor
  · refine le_trans ?_ hx.1
    rw [neg_le,loVal,← neg_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ ((Ridge.le_trunc _ _).trans (le_max_left _ _)))
      unit_pos.le
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  refine hx.2.trans ?_
  unfold hiVal
  refine div_le_div_of_nonneg_right (le_trans ?_ ((Ridge.le_trunc _ _).trans (le_max_right _ _)))
    unit_pos.le
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end VortexM2.Prism
