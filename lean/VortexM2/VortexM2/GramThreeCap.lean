import VortexM2.GramCompose
import VortexM2.GramSum
import VortexM2.SoloRows

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}
variable {r : ℕ} {A T : Op} {C D Z : ℝ}

open Low

def E3 (e : Low.e3) : Op :=
  invD (m := 3) (c := c3) (a := 88/1000) (Y := 24/100000000000)
    (C := 700) (by decide) c3_sum (by norm_num) e

theorem pair_three (e : Low.e3) (i : Fin 1) (f : WeightedBanach) :
    |pair (Solo.correction.v i) (E3 e f)| ≤ 28 * ‖f‖ := by
  have hc : ContinuousOn Solo.ratio (Icc 0 Real.pi) := by
    unfold Solo.ratio
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have := ht.1
    positivity
  change |pair Solo.v (E3 e f)| ≤ _
  refine control (toll_int hc) toll_three ?_ f
  intro g t ht
  let x : PhaseInterval := ⟨t,ht.1.le,ht.2⟩
  have he : clampPhase t = x := clampPhase_at_interval x
  have hp : diag 3 Solo.F t ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<88/1000) (e.lower x))
  rw [he,Solo.v,Solo.B_eq x.2,toll]
  change _ * ((-diag 3 Solo.F t)⁻¹ * g.1 x) = _
  rw [inv_neg]
  field_simp
  dsimp only [x]
  ring

theorem cap_three (e : Low.e3) : ‖(V Solo.correction).comp (E3 e)‖ ≤ 40 := by
  have he : ‖E3 e‖ ≤ 1/(88/1000) :=
    (Low.diagonal (m := 3) (c := c3) (a := 88/1000) (Y := 24/100000000000)
      (C := 700) (by decide) c3_sum (by norm_num) e).2.2
  refine (compose Solo.correction he (by norm_num : (0:ℝ) ≤ 28) ?_ (pair_three e)).trans
    (by norm_num)
  intro x
  rw [Fin.sum_univ_one]
  change |Solo.u x| ≤ 1
  have hd : 0 < (x:ℝ)+1/8 := add_pos_of_nonneg_of_pos x.2.1 (by norm_num)
  rw [Solo.u,abs_of_nonneg (div_nonneg x.2.1 hd.le),div_le_iff₀ hd,one_mul]
  exact le_add_of_nonneg_right (by norm_num)

#print axioms cap_three

end
end VortexM2.Gram
