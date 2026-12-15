import VortexM2.FastQRead

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}

def weights : List ℕ → Poly
  | [] => []
  | j::js => ((j:ℤ)-unit) :: weights js

variable {B d' : ℤ}

theorem compare (hB : (0:ℝ) < B) (hx : |x| ≤ 3/5)
    (hc : check B d' p' c = true) :
    |(d':ℝ)*val p' (2*x) - (B:ℝ)*val (weights c) x| ≤ 3*B := by
  induction p' generalizing d' c with
  | nil =>
    cases c with
    | nil => simp only [val,weights,mul_zero,sub_zero,abs_zero]; positivity
    | cons => simp [check] at hc
  | cons a ps ih =>
    have step (b M N : ℝ) (he : |(a:ℝ)*d' - (B:ℝ)*b| ≤ B)
        (ht : |((2*d':ℤ):ℝ)*M - (B:ℝ)*N| ≤ 3*B) :
        |(d':ℝ)*((a:ℝ)+2*x*M) - (B:ℝ)*(b+x*N)| ≤ 3*B := by
      have hh := mul_le_mul hx ht (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at hh
      push_cast at hh
      rw [show (d':ℝ)*((a:ℝ)+2*x*M) - (B:ℝ)*(b+x*N) =
        (a*d'-(B:ℝ)*b) + x*(2*(d':ℝ)*M - B*N) by ring]
      exact (abs_add_le _ _).trans ((add_le_add he hh).trans (by linarith only [hB]))
    cases c with
    | nil =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
      have hh := step 0 _ _ (by rw [mul_zero,sub_zero];exact_mod_cast hc.1) (ih hc.2)
      simpa only [val,weights,mul_zero,add_zero] using hh
    | cons j js =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
      rw [weights,val,val]
      exact step _ _ _ (by exact_mod_cast hc.1) (ih hc.2)

theorem spec (ha : Atlas.test A = true) (ht : test A c = true) (hx : x ∈ Ioc (0:ℝ) (1/80)) :
    |(unit:ℝ)*mellinQ (Hol.source A) x - val (weights c) (48*x)| ≤ 3 := by
  have hp : (0:ℝ) < 96*(Atlas.base A:ℝ) := mul_pos (by norm_num) (Atlas.base_r _)
  have he : |48*x| ≤ 3/5 := by rw [abs_le];constructor <;> linarith only [hx.1,hx.2]
  have hh := compare (B := 96*Atlas.base A) (p' := unpack 97 (Atlas.raw A 0)) (c:=c) (d':=unit)
    (by push_cast;exact hp) he ht
  have hv : 2*(48*x) = Atlas.point 0 x := by
    norm_num [Atlas.point,Atlas.center,Atlas.radius]
    ring
  rw [read_eval ha,hv,Atlas.vector_val] at hh
  push_cast at hh
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
  rw [sub_mul, mul_right_comm, mul_comm (val (weights c) (48*x))]
  rw [mul_assoc]
  exact hh

end
end VortexM2.FastQ
