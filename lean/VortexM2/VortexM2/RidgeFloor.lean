import VortexM2.RidgeSum
import VortexM2.RidgePrice
import VortexM2.RidgeVerified

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem divider_pos (m : ℕ) : 0 < (divider m:ℝ) := by unfold divider; split <;> norm_num

theorem charge {w r : ℕ} {X : ℤ} (hw : 0 < (w:ℝ))
    (h : Int.ofNat (88*j^2*r*prec*unit) ≤
      Int.ofNat (7*80*w) * (X - Int.ofNat (64*27*prec*unit))) :
    1/(w:ℝ)*(tick*((j:ℝ)^2*r/80))*(4*Real.pi) ≤ tick * ((X:ℝ)/(P*U)-64*27) := by
  have hh := Int.cast_le (R:=ℝ) |>.mpr h
  simp only [Int.ofNat_eq_coe, Int.cast_natCast, Int.cast_mul, Int.cast_sub,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  rw [show 1/(w:ℝ)*(tick*((j:ℝ)^2*r/80))*(4*Real.pi) =
    tick*((4*Real.pi*((j:ℝ)^2*r))/(80*w)) by ring]
  apply mul_le_mul_of_nonneg_left _ tick_pos.le
  have he := mul_le_mul_of_nonneg_right (show 4*Real.pi ≤ 88/7 by linarith [Real.pi_lt_d4])
    (show 0 ≤ (j:ℝ)^2*r by positivity)
  refine le_trans (div_le_div_of_nonneg_right he (by positivity)) ?_
  rw [le_sub_iff_add_le,le_div_iff₀ (mul_pos pp up)]
  have hp := pp
  have hu := up
  field_simp
  norm_num [prec,unit] at hh ⊢
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem floor (hf : Data F) (h : Covers m F)
    (hc : ∀ i ∈ Ico 18 128, pass m i = true) (hd : d ∈ Ioc (1/100) Real.pi) :
    1/(divider m:ℝ) ≤ Low.diag m F d := by
  have hd' : d ∈ Ioc 0 Real.pi := ⟨by linarith only [hd.1],hd.2⟩
  obtain ⟨i,hi,hi'⟩ := locate hd
  have hp : 0 < endpointWeight d := zero_lt_one.trans_le
    (endpointWeight_ge_one ⟨d,hd'.1.le,hd.2⟩ hd'.1)
  rw [Low.diag,if_neg hd'.1.ne',Sector.boundary,one_div (4*Real.pi),inv_mul_eq_div,
    le_div_iff₀ (mul_pos hd'.1 hp),le_div_iff₀ (by positivity)]
  have he := hc i hi
  unfold pass at he
  dsimp only at he
  have hq := charge (divider_pos m) (j:=i+1) (r:=need (i+1)) (X:=total m i 125) (of_decide_eq_true he)
  have hs : i ∈ Ico 3 128 := ⟨le_trans (by decide) hi.1,hi.2⟩
  refine le_trans ?_ (hq.trans (row hf h hd' ((h i hs).2 d hi').1))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_le hd' ⟨Nat.succ_pos _,hi.2⟩ hi'.2) (div_nonneg zero_le_one (divider_pos m).le)) (by positivity)

end
end VortexM2.Ridge
