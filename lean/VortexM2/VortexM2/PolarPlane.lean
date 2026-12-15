import VortexM2.PolarTail

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}

def along (a p h : ℝ) := anti a (h-p) - anti a (-p)

def line (a p h : ℤ) := signed a (h-p) - signed a (-p)

def kernel (p u h : ℤ) (q : ℕ) : ℤ :=
  2*signed u h - line (u-radix) p h - line (u+radix) p h - 2*p*tail q

theorem cancel (p u q : ℝ) :
    plane p u q = 2*anti u (u*q) - along (u-1) p (u*q) -
      along (u+1) p (u*q) - p*(2*Real.log (1+q^2)) := by
  unfold Primitive.plane Primitive.moved along anti
  ring

theorem line_error (h : PlaneFit.Box p u q) (ha : PlaneFit.side a)
    (ea : (A:ℝ) = radix*a) (ep : (P:ℝ) = radix*p) (eh : (H:ℝ) = radix*(u*q)) :
    |along a p (u*q) - decode (line A P H)| ≤ 1/2^147 := by
  have ht : ((H-P:ℤ):ℝ) = radix*(u*q-p) := by rw [Int.cast_sub,eh,ep,mul_sub]
  have hn : ((-P:ℤ):ℝ) = radix*(-p) := by rw [Int.cast_neg,ep,mul_neg]
  rw [along,line,decode_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (anti_error ha h.minus ea ht)
    (anti_error ha h.neg ea hn)).trans (by norm_num))

theorem kernel_error (h : PlaneFit.Box p u q)
    (ep : (P:ℝ) = radix*p) (eu : (U:ℝ) = radix*u)
    (eh : (H:ℝ) = radix*(u*q)) (eq : (n:ℝ) = FastQ.unit*q) :
    |plane p u q - decode (kernel P U H n)| ≤ 1/2^145 := by
  obtain ⟨h₁,h₂,h₃⟩ := PlaneFit.three h.mem
  have ha : |2*anti u (u*q) - 2*decode (signed U H)| ≤ 2*(1/2^148) := by
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (anti_error h₁ h.prod eu eh) (by norm_num)
  have hb := line_error (A:=U-radix) h h₂ (by push_cast;rw [eu,mul_sub,mul_one]) ep eh
  have hc := line_error (A:=U+radix) h h₃ (by push_cast;rw [eu,mul_add,mul_one]) ep eh
  have ht := last h ep eq
  rw [cancel,kernel,decode_sub,decode_sub,decode_sub,decode_two,
    sub_sub_sub_comm, sub_sub_sub_comm (2*anti u (u*q) - along (u-1) p (u*q)),
    sub_sub_sub_comm (2*anti u (u*q))]
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) hc)) ht).trans
      (by norm_num))

end
end VortexM2.Polar
