import VortexM2.OffsetPack
import VortexM2.TipSize

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

open Margin (w)

/-- Common lower endpoints of the moment quadratures. -/
def beginAt (m : ℕ) : ℝ := if m = 2 then 1/2^25 else 1/2^16

def initialLog (m : ℕ) := Real.log (Clip.limit (corner m))

theorem range_begin (m : ℕ) : beginAt m ∈ Ioc 0 Real.pi ∧
    beginAt m ≤ 1/100 ∧ 8*beginAt m ≤ corner m := by
  unfold beginAt corner
  split <;> norm_num <;> linarith only [Real.pi_gt_three]

theorem phase (ht : t ∈ Ioc 0 (beginAt m)) : t ∈ Ioc 0 Real.pi :=
  Ioc_subset_Ioc le_rfl (range_begin m).1.2 ht

theorem constant_log (h : Prism.Order m F) (ht : t ∈ Ioc 0 (beginAt m)) :
    Real.log (max (kernelN t (F t)) (Clip.limit (corner m))) = initialLog m := by
  have hy := (h.hf.range t (phase ht)).1
  have hu := h.bound t (phase ht)
  have hc := Tip.cosh_small (show F t ∈ Icc 0 (1/50) from
    ⟨hy,by linarith only [hu,ht.2,(range_begin m).2.1]⟩)
  have hv : 8*t ≤ corner m := by linarith only [ht.2,(range_begin m).2.2]
  have hn : kernelN t (F t) ≤ Clip.limit (corner m) := by
    refine le_trans ?_ (mul_le_mul Prism.lo_radius (pow_le_pow_left₀
      (mul_nonneg (by norm_num) ht.1.le) hv 2) (sq_nonneg _) (by positivity))
    rw [kernelN]
    linarith only [hc,pow_le_pow_left₀ hy hu 2,one_sub_cos_le_quad t,sq_nonneg t]
  rw [max_eq_right hn,initialLog]

def Near (m : ℕ) (G : ℝ → ℝ) (z : ℝ) :=
  ∀ t ∈ Ioc 0 (beginAt m), |G t-z| ≤ 64*t

theorem weight_diff (h : Prism.Order m F) (ht : t ∈ Ioc 0 (beginAt m)) :
    |w m F t-1| ≤ 2*t := by
  have hm : 2 ≤ m := by rcases h.small with h|h <;> omega
  have hy := (h.hf.range _ (phase ht)).1
  have hg := Exchange.weight_diff hm hy le_rfl
  rw [show weight m 0 = 1 by simp [weight],sub_zero,abs_of_nonneg hy] at hg
  exact hg.trans (h.bound _ (phase ht))

theorem near_weight (h : Prism.Order m F) : Near m (w m F) 1 := by
  intro t ht
  exact (weight_diff h ht).trans (by linarith only [ht.1])

theorem near_radial (h : Prism.Order m F) : Near m (radial m F) (initialLog m) := by
  intro t ht
  have hv := Prism.front_log m t (h.hf.range _ (phase ht))
  rw [constant_log h ht] at hv
  rw [radial,constant_log h ht,← sub_one_mul,abs_mul]
  exact (mul_le_mul (weight_diff h ht) hv (abs_nonneg _)
    (mul_nonneg two_pos.le ht.1.le)).trans_eq (by ring)

theorem basis_cap (j : ℕ) (ht : t ∈ Ioc 0 (beginAt 2)) : |basis j t| ≤ 10 := by
  have hp := ht.1
  have hx : Dozen.arg t ∈ Icc (-1:ℝ) 1 := by
    rw [Dozen.arg,Dozen.coord,← mul_div_assoc]
    constructor
    · exact le_sub_iff_add_le.mpr (by rw [neg_add_cancel];positivity)
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [ht.2,(range_begin 2).2.1]
  rw [basis,abs_div,abs_of_pos (show 0 < 1024*(t+1/4)^2 by positivity),
    div_le_iff₀ (by positivity)]
  linarith only [chebEval_abs_le_one j hx.1 hx.2,hp,sq_nonneg t]

theorem near_pair (h : Prism.Order m F) (hp : ∀ t ∈ Ioc 0 (beginAt m), |P t| ≤ 10) :
    Near m (fun t => P t*F t) 0 ∧ Near m (fun t => P t*vertical m F t) 0 := by
  have hb (t : ℝ) (ht : t ∈ Ioc 0 (beginAt m)) (y : ℝ) (hy : |y| ≤ 2*t) :
      |P t*y-0| ≤ 64*t := by
    rw [sub_zero,abs_mul]
    exact (mul_le_mul (hp t ht) hy (abs_nonneg _) (by norm_num)).trans
      (by linarith only [ht.1])
  refine ⟨fun t ht => hb _ ht _ ?_,fun t ht => hb _ ht _ (h.height (phase ht))⟩
  rw [abs_of_nonneg (h.hf.range _ (phase ht)).1]
  exact h.bound _ (phase ht)

end
end VortexM2.Offset
