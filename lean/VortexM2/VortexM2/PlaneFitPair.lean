import VortexM2.PlaneFitLog

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}

theorem anti_close (ha : side a) (hb : side b) (hx : x ∈ span) (hy : y ∈ span)
    (hd : |a-b| ≤ 1/2^320) (he : |x-y| ≤ 1/2^162) :
    |logAnti a x - logAnti b y| ≤ 1/2^154 := by
  refine (abs_sub_le _ (logAnti b x) _).trans ?_
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hd gi.le) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : (0:ℝ) ≤ 5*R)
  exact (add_le_add ((anti_side ha hb hx).trans ht)
    ((anti_diff hb hx hy).trans (mul_le_mul_of_nonneg_left he (by norm_num)))).trans
      (by norm_num [R,gap])

structure Box (p u q : ℝ) : Prop where
  center : p ∈ Icc (0:ℝ) 2
  mem : Hol.Regular u
  height : q ∈ Icc (0:ℝ) 2

theorem Box.prod (h : Box p u q) : u*q ∈ span := by
  have hp := (Disk.positive h.mem.mem).le
  exact ⟨le_trans (by norm_num) (mul_nonneg hp h.height.1),
    (mul_le_mul h.mem.mem.2 h.height.2 h.height.1 rp.le).trans (by linarith only [rp])⟩

theorem Box.minus (h : Box p u q) : u*q-p ∈ span := by
  have hh := mul_nonneg (Disk.positive h.mem.mem).le h.height.1
  exact ⟨by linarith only [hh,h.center.2],by linarith only [h.prod.2,h.center.1]⟩

theorem Box.neg (h : Box p u q) : -p ∈ span :=
  ⟨by linarith only [h.center.2],by linarith only [h.center.1,rp]⟩

structure Pair (p u q x v y : ℝ) : Prop where
  src : Box p u q
  dst : Box x v y
  center : |p-x| ≤ 1/2^224
  loc : |u-v| ≤ 1/2^320
  height : |q-y| ≤ 1/2^224

theorem Pair.prod (h : Pair p u q x v y) : |u*q - v*y| ≤ 1/2^163 := by
  rw [show u*q-v*y = u*(q-y)+(u-v)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (Disk.positive h.src.mem.mem),abs_of_nonneg h.dst.height.1]
  refine (add_le_add (mul_le_mul h.src.mem.mem.2 h.height (abs_nonneg _) rp.le)
    (mul_le_mul h.loc h.dst.height.2 h.dst.height.1 (by positivity))).trans ?_
  norm_num [R]

end
end VortexM2.PlaneFit
