import VortexM2.FineLocate
import VortexM2.HolColumn

open Set MeasureTheory Filter
namespace VortexM2.Fine
noncomputable section
open Finset Polynomial
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i j : Fin 32} {k n : ℕ}

theorem grid_anti : StrictAnti (fun j : Fin 176 => RootGrid.node 176 j) := by
  intro a b h
  have hd : (a.val:ℝ) < b.val := by exact_mod_cast (show a.val < b.val from h)
  have hu : (b.val:ℝ) + 1 ≤ 176 := by exact_mod_cast b.isLt
  unfold RootGrid.node
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · unfold RootGrid.theta
    positivity
  · unfold RootGrid.theta
    rw [div_le_iff₀ (by positivity), mul_comm Real.pi]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) Real.pi_pos.le
  · unfold RootGrid.theta
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith only [hd])
      Real.pi_pos) (by positivity)

theorem ordered (j : Fin 176) : RootGrid.node 176 j ∈ bin j := by
  choose f hf using locate
  have hm : StrictMono f := by
    intro a b h
    have hsep := arg_strict (separated (show a.val < b.val from h) b.isLt)
    have ht := ((hf b).2.trans_lt hsep).trans_le (hf a).1
    exact grid_anti.lt_iff_lt.mp ht
  have he : f j = j := le_antisymm hm.apply_le hm.le_apply
  simpa only [he] using hf j

def param (j : ℕ) : ℝ := (zi j : ℝ) / scale

theorem param_bounds (hj : n < 176) :
    param n ≤ Hol.param (RootGrid.node 176 n) ∧
    Hol.param (RootGrid.node 176 n) ≤ param n + 1 / scale := by
  have hh : arg (zi n) ≤ RootGrid.node 176 n ∧
      RootGrid.node 176 n ≤ arg (zi n + 1) := ordered ⟨n,hj⟩
  unfold arg at hh
  rw [Nat.cast_add, Nat.cast_one, add_div] at hh
  unfold Hol.param param
  constructor <;> linarith only [hh.1, hh.2]

theorem param_error (hj : n < 176) :
    |Hol.param (RootGrid.node 176 n) - (zi n : ℝ) / 2^384| ≤ 1 / 2^384 := by
  have he : |Hol.param (RootGrid.node 176 n) - param n| ≤ 1 / scale := by
    rw [abs_of_nonneg (sub_nonneg.mpr (param_bounds hj).1)]
    exact sub_le_iff_le_add'.mpr (param_bounds hj).2
  simpa only [param, scale, Nat.cast_pow, Nat.cast_ofNat] using he

end
end VortexM2.Fine
