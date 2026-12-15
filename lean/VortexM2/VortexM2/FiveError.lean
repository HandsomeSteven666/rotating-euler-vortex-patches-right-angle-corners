import VortexM2.FiveMoment

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def trunc (l u t x z : ℝ) := partialSum (fun n => freq n x z * moment l u t n)
def err (x : ℝ) := min (1/64) (x/4)

theorem cut_error (h : Side l u t) (hz : 0 ≤ z) (x : ℝ) :
    |correction l u t x z - trunc l u t x z| ≤ err z := by
  have hs := correction_sum h.1 h.2.1 t x z
  have hf (n : ℕ) (hn : 0 < n) (b : ℝ) (hb : |freq n x z| ≤ b) :
      |freq n x z * moment l u t n| ≤ b * (1/(n:ℝ)) := by
    have hm := moment_mem h hn
    rw [abs_mul,abs_of_nonneg hm.1]
    exact mul_le_mul hb hm.2 hm.1 ((abs_nonneg _).trans hb)
  apply le_min
  · have hu := remainder (g := fun i => 1/(i:ℝ)^2) hs (fun i => by positivity) (by
      intro i hi
      have hi' : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      apply (hf (i+1) (by omega) _ (freq_le _ _ _)).trans
      push_cast
      exact tail_scalar hi')
    norm_num at hu
    exact hu
  have hu := remainder (g := fun i => 2*z/i) hs (fun i => by positivity) (by
    intro i hi
    have hi' : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    apply (hf (i+1) (by omega) _ (freq_near _ _ hz)).trans
    push_cast
    exact near_scalar hi' hz)
  apply hu.trans_eq
  push_cast
  ring

theorem err_mono (h : z ≤ x) : err z ≤ err x :=
  min_le_min le_rfl (div_le_div_of_nonneg_right h (by norm_num))

end
end VortexM2.Five
