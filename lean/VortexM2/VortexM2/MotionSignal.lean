import VortexM2.MotionRoof

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

variable {p q : ℝ}

def block (m : ℕ) (d s t y p q : ℝ) :=
  p*K m d t s y - q*kernelW d t s y

def signal (m : ℕ) (G : ℝ → ℝ) (v : E) (d : PhaseInterval) (s : ℝ) :=
  weight m (G s) * block m d s (G d) (G s) (sourceDirection v s) (d*v.1 d)

theorem linear {X Y : ℝ} (hb : |p| ≤ M*s) (hc : |q| ≤ M*d) :
    |p*X - q*Y| ≤ M*(s*|X|+d*|Y|) := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

theorem point (hm : 2 ≤ m) (h : Move d s t y u z)
    (hb : |p| ≤ M*s) (hc : |q| ≤ M*d) :
    |weight m z*block m d s u z p q - weight m y*block m d s t y p q| ≤
      M*cost m d s t y u z := by
  let A := block m d s u z p q
  let B := block m d s t y p q
  have hB : |B| ≤ M*amp m d s t y := linear hb hc
  have hA : |A-B| ≤ M*drift m d s t y u z := by
    unfold A B block
    rw [show p*K m d u s z-q*kernelW d u s z-(p*K m d t s y-q*kernelW d t s y) =
      p*(K m d u s z-K m d t s y) - q*(kernelW d u s z-kernelW d t s y) by ring]
    exact linear hb hc
  have hw := (w_lip hm h.hy.le h.hz.le).trans h.hypos
  change |weight m z*A-weight m y*B| ≤ _
  rw [show weight m z*A-weight m y*B = weight m z*(A-B)+(weight m z-weight m y)*B by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < weight m z from Real.exp_pos _)]
  have he := mul_le_mul hw hB (abs_nonneg _) (mul_pos rp h.hs.1.1).le
  unfold cost
  linarith only [he,hA,mul_le_of_le_one_left (abs_nonneg (A-B)) (weight_le m h.hz.le)]

theorem norm_eval (d : PhaseInterval) (v : E) : |(d:ℝ)*v.1 d| ≤ ‖v‖*d := by
  have h : |v.1 d| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v.1 d
  rw [abs_mul,abs_of_nonneg d.2.1,mul_comm]
  exact mul_le_mul_of_nonneg_right h d.2.1

theorem point_base (hm : 2 ≤ m) (hc : Small c) (hx : x ∈ region)
    {d : PhaseInterval} (hd : 0 < (d:ℝ)) (v : E) (hs : Regular d s) :
    |signal m (graph c x) v d s| ≤ ‖v‖*base d s := by
  have h := At.of_graph hc hx ⟨hd,d.2.2⟩ hs
  rw [signal,abs_mul,abs_of_pos (show 0 < weight m (graph c x s) from Real.exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le m h.hy.le)).trans ?_
  exact (linear ((Low.direction v).bd _ hs.1) (norm_eval d v)).trans
    (mul_le_mul_of_nonneg_left (size_all hm h) (norm_nonneg _))

end
end VortexM2.Motion
