import VortexM2.ShortFitSigns

open Set MeasureTheory Filter
namespace VortexM2.ShortFit
noncomputable section
open Sector RootGrid

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F G : ℝ → ℝ} {A : Wall.Poly}
variable {p : List ℤ} {α : ℤ}

def arg (v : ℕ) := (v:ℝ)/scale-1

theorem seven_cast (v : ℕ) (hx : arg v = Real.cos x) :
    (seven ((v:ℤ) - scale) : ℝ) =
    Real.cos ((7:ℕ) * x) * (scale:ℝ)^(7:ℕ) := by
  have he : (v:ℝ) - scale = Real.cos x * scale := by
    rw [← hx, arg, sub_mul, one_mul, div_mul_cancel₀ _ scale_pos.ne']
  have hh (t : ℝ) : chebEval 7 t = 64*t^7-112*t^5+56*t^3-7*t := by
    simp only [chebEval]
    ring
  rw [← chebEval_cos,hh]
  unfold seven
  push_cast
  rw [he]
  ring

theorem double_cast {w : ℤ}
    (h : (w:ℝ) = Real.cos ((n:ℝ) * x) * (scale:ℝ)^n) :
    (dbl n w : ℝ) = Real.cos (((2*n:ℕ):ℝ) * x) * (scale:ℝ)^(2*n) := by
  unfold dbl
  push_cast
  rw [h, mul_assoc (2:ℝ), Real.cos_two_mul, mul_pow, ← pow_mul, mul_comm n 2]
  ring

def trig (x : ℝ) : ℝ := Real.cos (112 * Real.arccos x)

theorem poly_cast (v : ℕ) (hv : arg v ∈ Icc (-1:ℝ) 1) :
    (poly112 v : ℝ) = trig (arg v) * (scale:ℝ)^112 := by
  have he := seven_cast v (Real.cos_arccos hv.1 hv.2).symm
  have hh := double_cast (double_cast (double_cast (double_cast he)))
  norm_num at hh
  exact hh

theorem arg_strict : StrictMono arg := by
  intro a b h
  have ht : (a:ℝ) < b := by exact_mod_cast h
  exact sub_lt_sub_right (div_lt_div_of_pos_right ht scale_pos) _

theorem arg_mem (v : ℕ) (hv : v ≤ 2*scale) : arg v ∈ Icc (-1:ℝ) 1 := by
  have ht : (v:ℝ) ≤ 2*scale := by exact_mod_cast hv
  have hu := (div_le_iff₀ scale_pos).mpr ht
  have hl := div_nonneg (Nat.cast_nonneg (α:=ℝ) v) scale_pos.le
  unfold arg
  constructor <;> linarith only [hl,hu]

theorem angle_index (hx : x ∈ Icc (-1:ℝ) 1) (h : trig x = 0) :
    ∃ j : Fin 112, x = RootGrid.node 112 j := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
  have hp := Real.pi_pos
  have hl : 0 ≤ (2*(k:ℝ)+1)*Real.pi := by
    linarith only [Real.arccos_nonneg x, hk]
  have hu : (2*(k:ℝ)+1)*Real.pi ≤ 224*Real.pi := by
    linarith only [Real.arccos_le_pi x, hk]
  have h₀ : (0:ℤ) ≤ 2*k+1 := by
    exact_mod_cast nonneg_of_mul_nonneg_left hl hp
  have h₁ : 2*k+1 ≤ (224:ℤ) := by
    exact_mod_cast le_of_mul_le_mul_right hu hp
  refine ⟨⟨k.toNat, by omega⟩, ?_⟩
  have he : Real.arccos x = RootGrid.theta 112 k.toNat := by
    unfold RootGrid.theta
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    norm_num
    linarith only [hk]
  change x = Real.cos (RootGrid.theta 112 k.toNat)
  rw [← he, Real.cos_arccos hx.1 hx.2]

def bin (i : Fin 112) : Set ℝ := Icc (arg (zi i)) (arg (zi i + 1))

theorem locate (i : Fin 112) : ∃ j : Fin 112, RootGrid.node 112 j ∈ bin i := by
  obtain ⟨_, hmax, _, hsign⟩ := gridCheck i
  have hl := arg_mem (zi i) (by omega)
  have hu := arg_mem (zi i + 1) hmax.le
  have ha : arg (zi i) ≤ arg (zi i + 1) := (arg_strict (Nat.lt_succ_self _)).le
  have he : (poly112 (zi i) : ℝ) * (poly112 (zi i+1) : ℝ) < 0 := by exact_mod_cast hsign
  rw [poly_cast _ hl, poly_cast _ hu, mul_mul_mul_comm] at he
  have hs := scale_pos
  have ht : trig (arg (zi i)) * trig (arg (zi i + 1)) < 0 :=
    neg_of_mul_neg_left he (by positivity)
  have hc : Continuous trig :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_arccos)
  have hb : (0:ℝ) ∈ trig '' bin i := by
    rcases mul_neg_iff.mp ht with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact intermediate_value_Icc' ha hc.continuousOn ⟨h'.le,h.le⟩
    · exact intermediate_value_Icc ha hc.continuousOn ⟨h.le,h'.le⟩
  obtain ⟨y, hy, hz⟩ := hb
  obtain ⟨j, rfl⟩ := angle_index ⟨hl.1.trans hy.1, hy.2.trans hu.2⟩ hz
  exact ⟨j, hy⟩

theorem separated {a b : ℕ} (hab : a < b) (hb : b < 112) :
    zi b + 1 < zi a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hs : zi (b+1) + 1 < zi b := (gridCheck ⟨b, by omega⟩).2.2.1
    by_cases h : a = b
    · rwa [h]
    · have := ih (by omega) (by omega)
      omega

theorem grid_anti : StrictAnti (fun j : Fin 112 => RootGrid.node 112 j) := by
  intro a b h
  have hd : (a.val:ℝ) < b.val := by exact_mod_cast (show a.val < b.val from h)
  have hu : (b.val:ℝ) + 1 ≤ 112 := by exact_mod_cast b.isLt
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

theorem ordered (j : Fin 112) : RootGrid.node 112 j ∈ bin j := by
  choose f hf using locate
  have hm : StrictMono f := by
    intro a b h
    have hsep := arg_strict (separated (show a.val < b.val from h) b.isLt)
    have ht := ((hf b).2.trans_lt hsep).trans_le (hf a).1
    exact grid_anti.lt_iff_lt.mp ht
  have he : f j = j := le_antisymm hm.apply_le hm.le_apply
  simpa only [he] using hf j

theorem node_error (hj : j < 112) :
    |node 112 j - arg (zi j)| ≤ 1/2^96 := by
  have hv : arg (zi j) ≤ node 112 j ∧ node 112 j ≤ arg (zi j + 1) := ordered ⟨j,hj⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
  apply sub_le_iff_le_add'.mpr
  refine hv.2.trans_eq ?_
  rw [arg,arg,Nat.cast_add,Nat.cast_one,add_div,scale,Nat.cast_pow,Nat.cast_ofNat]
  ring

end
end VortexM2.ShortFit
