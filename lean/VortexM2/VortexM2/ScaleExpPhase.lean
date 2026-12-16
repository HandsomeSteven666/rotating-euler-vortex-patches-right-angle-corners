import VortexM2.ScaleExpKernel

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

theorem phase_cost (hn : (n:ℝ)/scale ≤ 32) :
    |Real.cos ((n:ℝ)/scale) - (decode (run (phase n))).re| ≤ 1/2^258 ∧
    |Real.sin ((n:ℝ)/scale) - (decode (run (phase n))).im| ≤ 1/2^258 := by
  have hp : 0 ≤ (n:ℝ)/scale := by positivity
  have h₁ : ‖decode (phase n)‖ ≤ 32 := by
    rw [phase_eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hp]
    exact hn
  have h₂ : (decode (phase n)).re ≤ 0 := by simp [phase_eq]
  have he := accuracy h₁ h₂
  have ha := (Complex.abs_re_le_norm _).trans he
  have hb := (Complex.abs_im_le_norm _).trans he
  simpa [Complex.sub_re,Complex.sub_im,phase_eq,Complex.exp_re,Complex.exp_im] using And.intro ha hb

def read (i : ℤ) := (i:ℝ)/scale
def clip (l i : ℤ) := min (scale:ℤ) (max l i)

theorem clip_cost {l i : ℤ} (hx : x ∈ Icc (read l) 1) (he : |x-read i| ≤ y) :
    read (clip l i) ∈ Icc (read l) 1 ∧ |x-read (clip l i)| ≤ y := by
  have h : read (scale:ℤ) = 1 := by rw [read,Int.cast_natCast,div_self scale_pos.ne']
  have hm : Monotone read := fun _ _ h =>
    div_le_div_of_nonneg_right (Int.cast_le.mpr h) scale_pos.le
  rw [clip,hm.map_min,hm.map_max,h]
  have hy := (abs_nonneg _).trans he
  rw [abs_le] at he ⊢
  constructor
  · exact ⟨le_min (hx.1.trans hx.2) (le_max_left _ _),min_le_left _ _⟩
  · constructor
    · apply le_sub_iff_add_le'.mpr
      rw [← sub_eq_add_neg,sub_le_iff_le_add]
      exact le_trans (min_le_right _ _) (max_le (by linarith only [hx.1,hy])
        (by linarith only [he.1]))
    · rw [sub_le_iff_le_add,← min_add_add_left]
      exact le_min (by linarith only [hx.2,hy])
        (by linarith only [he.2,le_max_right (read l) (read i)])

end
end VortexM2.ScaleExp
