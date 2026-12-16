import VortexM2.ScaleExpSquare

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

def run (X : Word) := ladder (start X 19 0) 20

theorem accuracy {X : Word} (hx : ‖decode X‖ ≤ 32) (hr : (decode X).re ≤ 0) :
    ‖Complex.exp (decode X) - decode (run X)‖ ≤ 1/2^258 := by
  have hb := base_bound hx
  have he := start_cost X (hb.trans (by norm_num)) 19 0
  have ht : ‖Complex.exp (base X) - decode (start X 19 0)‖ ≤ budget 0 :=
    (tri _ _ _).trans ((add_le_add (poly_cost hb) he).trans (by norm_num [budget,scale]))
  have hn : ‖Complex.exp (base X)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,base,Complex.div_natCast_re]
    exact div_nonpos_of_nonpos_of_nonneg hr (by positivity)
  have hz := many hn ht (by decide : 20 ≤ 20)
  have hp : (shrink:ℂ) ≠ 0 := by norm_num [shrink]
  change ‖Complex.exp (base X) ^ shrink - decode (run X)‖ ≤ budget 20 at hz
  rw [← Complex.exp_nat_mul,base,mul_div_cancel₀ _ hp] at hz
  exact hz.trans (by norm_num [budget])

def phase (n : ℕ) : Word := ⟨0,n⟩
def negative (n : ℕ) : Word := ⟨-(n:ℤ),0⟩

theorem phase_eq (n : ℕ) : decode (phase n) = ((n:ℝ)/scale:ℝ)*Complex.I := by
  apply Complex.ext <;> simp [decode,phase]

theorem negative_eq (n : ℕ) : decode (negative n) = ((-((n:ℝ)/scale):ℝ):ℂ) := by
  apply Complex.ext <;> simp [decode,negative,neg_div]

theorem exponential (hn : (n:ℝ)/scale ≤ 32) :
    |Real.exp (-((n:ℝ)/scale)) - (decode (run (negative n))).re| ≤ 1/2^258 := by
  have hp : 0 ≤ (n:ℝ)/scale := by positivity
  have h₁ : ‖decode (negative n)‖ ≤ 32 := by
    rw [negative_eq,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg hp]
    exact hn
  have h₂ : (decode (negative n)).re ≤ 0 := by
    rw [negative_eq,Complex.ofReal_re]
    exact neg_nonpos.mpr hp
  have he := (Complex.abs_re_le_norm _).trans (accuracy h₁ h₂)
  rwa [Complex.sub_re,negative_eq,← Complex.ofReal_exp,Complex.ofReal_re] at he

end
end VortexM2.ScaleExp
