import VortexM2.SlateBases

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

abbrev unit : ℝ := 1000000000

theorem progression {T g : ℕ} (h : Good T g) (hz : 0 ≤ z)
    (hr : |unit * Real.exp (-z) - g| ≤ 1) (hi : i < 75) :
    |unit * Real.exp (-(i:ℝ)*z) - extract T i| ≤ 3*i := by
  induction i with
  | zero => norm_num [h.1,unit]
  | succ i ih =>
    have ha := ih (by omega)
    have hp := (h.2.2 ⟨i,by omega⟩)
    have hb : (extract T i:ℝ)*g ≤ (extract T (i+1):ℝ)*unit+2000000000 := by
      unfold unit
      exact_mod_cast hp.1
    have hc : (extract T (i+1):ℝ)*unit ≤ (extract T i:ℝ)*g+2000000000 := by
      unfold unit
      exact_mod_cast hp.2
    have hd : |(extract T i:ℝ)| ≤ unit := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      unfold unit
      exact_mod_cast h.2.1 ⟨i,by omega⟩
    have hm : |Real.exp (-z)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr hz
    have hh := mul_le_mul ha hm (abs_nonneg _) (by positivity)
    have hk := mul_le_mul hd hr (abs_nonneg _) (by norm_num [unit])
    rw [← abs_mul,mul_one,abs_le] at hh hk
    rw [Nat.cast_succ,show -((i:ℝ)+1)*z = -i*z + -z by ring,Real.exp_add,abs_le]
    unfold unit at hh hk hb hc ⊢
    constructor <;> linarith only [hh.1,hh.2,hk.1,hk.2,hb,hc]

theorem divide (m n : ℕ) (hn : 0 < n) :
    |(m:ℝ)/n - ((m/n:ℕ):ℝ)| ≤ 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : ((m/n:ℕ):ℝ) * n ≤ m := by exact_mod_cast Nat.div_mul_le_self m n
  have hu : (m:ℝ) < (((m/n:ℕ):ℝ) + 1) * n := by
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ m hn
  rw [abs_le]
  constructor
  · linarith only [(le_div_iff₀ hp).mpr hl]
  linarith only [(div_lt_iff₀ hp).mpr hu]

theorem expInt_le (h : n < 5625) : expInt n ≤ 1000000000 := by
  have hu : extract intTab (n/75) ≤ 1000000000 := intTab_ok.2.1 ⟨_,by omega⟩
  have hv : extract fracTab (n%75) ≤ 1000000000 := fracTab_ok.2.1 ⟨_,by omega⟩
  exact Nat.div_le_div_right (Nat.mul_le_mul hu hv)

end
end VortexM2.Slate
