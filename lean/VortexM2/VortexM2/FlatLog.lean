import VortexM2.FlatQuad

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def norm2 (x v : ℝ) := x^2+v^2

theorem log_pair (ha : 0 < a) (hb : 0 < b)
    (hu : a-b ≤ z*b) (hl : b-a ≤ z*a) : |Real.log a - Real.log b| ≤ z := by
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : x-y ≤ z*y) :
      Real.log x - Real.log y ≤ z := by
    rw [← Real.log_div hx.ne' hy.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hy]
    linarith only [ht]
  exact abs_le.mpr ⟨by linarith only [aux hb ha hl],aux ha hb hu⟩

theorem log_error (h : Tiny d) (hne : x ≠ 0) (hx : |x| ≤ 5*start d) (hv : |v| ≤ 5*start d) :
    |Real.log (kernelN x v) - (Real.log (norm2 x v)-Real.log 2)| ≤ 4*d := by
  have hp : 0 < norm2 x v := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg _)
  have he : |kernelN x v - norm2 x v/2| ≤ d*norm2 x v := norm_error h hx hv
  have h0 := h.angle.1
  have h1 : d ≤ 1/4 := h.low.trans (by norm_num [Tail.cut])
  have hn : norm2 x v/4 ≤ kernelN x v := by
    linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_right h1 hp.le]
  rw [← Real.log_div hp.ne' two_pos.ne']
  apply log_pair ((by positivity : 0 < norm2 x v/4).trans_le hn) (by positivity)
  · linarith only [(abs_le.mp he).2,mul_pos h0 hp]
  linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_left hn h0.le]

def flatW (d t s y : ℝ) :=
  2*Real.log (norm2 s y) - Real.log (norm2 (s-d) (t-y)) - Real.log (norm2 (s+d) (t-y))

structure Region (d t s y : ℝ) : Prop where
  small : Tiny d
  target : t ∈ Icc 0 (2*d)
  angle : s ∈ Ioc 0 (start d)
  height : y ∈ Icc 0 (5*s)
  ne : s ≠ d

theorem Region.w_close (h : Region d t s y) :
    |kernelW d t s y - flatW d t s y| ≤ 20*d := by
  have hp := h.angle.1
  have hd := h.small.angle.1
  have hh := h.small.below
  have hs := h.angle.2
  have ht := h.target
  have hy := h.height
  have hv : |t-y| ≤ 5*start d := abs_le.mpr
    ⟨by linarith only [ht.1,hy.2,hs],by linarith only [ht.2,hy.1,hh,hd]⟩
  have ha := abs_le.mp (log_error h.small hp.ne' (by rw [abs_of_pos hp];linarith only [hs,hp])
    (v:=y) (by rw [abs_of_nonneg hy.1];linarith only [hy.2,hs]))
  have hb := abs_le.mp (log_error h.small (sub_ne_zero.mpr h.ne)
    (by rw [abs_le];constructor <;> linarith only [hp,hd,hh,hs]) hv)
  have hc := abs_le.mp (log_error h.small (add_pos hp hd).ne'
    (by rw [abs_of_pos (add_pos hp hd)];linarith only [hs,hh,hp]) hv)
  change |(2*t+2*Real.log (kernelN s y) - Real.log (kernelN (s-d) (t-y)) -
    Real.log (kernelN (s+d) (t-y))) - _| ≤ _
  rw [flatW,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,ht.1,ht.2,hd]

end
end VortexM2.Flat
