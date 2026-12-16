import VortexM2.BoundaryLogGridPair
import VortexM2.WingOrder
import VortexM2.WingPiece

open Set MeasureTheory Filter
namespace VortexM2.Wing
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}

open Primitive (rad)

def replacement (m n : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  (m:ℝ)/d^2 * ∑ k ∈ Finset.range m, part n k (mfoldPolarPoint m d (F d))
    (polarUnit (Orbit.angle m k s)) (rad m (F s))

def density (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  if d ≤ 1/16 then replacement m (order d) F d else shortDensity m F d

theorem replacement_error (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (hs : s ∈ Ioc 0 Real.pi) (hu : d ≤ 1/16) (n : ℕ) :
    |shortDensity m F d s - replacement m n F d s| ≤ cost d n := by
  have hh : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hl : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hp := hd.1
  have hx := hf.cap d hd
  have hy := (hf.cap s hs).1
  have hr : rad m (F s) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans (BoundaryLog.radius m hy)⟩
  have hv := motion_le m d hx.1
  have hb : ‖1-mfoldPolarPoint m d (F d)‖ ≤ 3*d := by
    refine (step_le m hp.le hx.1 hx.2.2).trans ?_
    rw [div_le_iff₀ (two_pos.trans_le hl)]
    linarith only [mul_le_mul_of_nonneg_left hl hp.le]
  rw [shortDensity,replacement,← mul_sub,← Finset.sum_sub_distrib,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/d^2)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun k hk => part_error hm hs hr hb hv hu n (Finset.mem_range.mp hk))) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_mul_eq_mul_div,← mul_assoc,← sq]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2) (by positivity)) (sq_nonneg d)).trans_eq ?_
  unfold cost
  field_simp
  ring

theorem error (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (q : Grids d) :
    |q.eval (shortDensity m F d)-q.eval (density m F d)| ≤ logCost := by
  unfold density
  split
  · next hu =>
    have hp := hd.1
    refine le_trans ?_ (fit hp hu)
    exact interval_cost hd (by unfold cost;positivity)
      (q.first.change fun _ _ hs => replacement_error hm hf hd (before hd hs).phase hu _)
      (q.second.change fun h _ hs => replacement_error hm hf hd (after hd h hs).phase hu _)
  rw [sub_self,abs_zero]
  norm_num [logCost]

end
end VortexM2.Wing
