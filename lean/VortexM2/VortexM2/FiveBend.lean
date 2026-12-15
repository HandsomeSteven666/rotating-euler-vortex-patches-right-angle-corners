import VortexM2.FiveTone
import VortexM2.RatElementaryEval

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

variable {f g : ℝ → ℝ}

def Bend (f : ℝ → ℝ) (k : ℝ) : Prop :=
  ∀ a b t : ℝ, t ∈ Icc 0 1 → |f ((1-t)*a+t*b) - ((1-t)*f a+t*f b)| ≤
    k*(t*(1-t)*(b-a)^2/2)

theorem Bend.add (hf : Bend f k) (hg : Bend g c) :
    Bend (fun x => f x+g x) (k+c) := by
  intro a b t ht
  rw [add_mul]
  apply le_trans _ (add_le_add (hf a b t ht) (hg a b t ht))
  apply le_trans _ (abs_add_le _ _)
  exact le_of_eq (congrArg _ (by ring))

theorem Bend.sub (hf : Bend f k) (hg : Bend g c) :
    Bend (fun x => f x-g x) (k+c) := by
  intro a b t ht
  rw [add_mul]
  apply le_trans _ (add_le_add (hf a b t ht) (hg a b t ht))
  apply le_trans _ (abs_sub _ _)
  exact le_of_eq (congrArg _ (by ring))

theorem Bend.scale (hf : Bend f k) (hc : 0 ≤ c) :
    Bend (fun x => c*f x) (c*k) := by
  intro a b t ht
  rw [mul_assoc c k]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf a b t ht) hc)
  rw [← abs_of_nonneg hc,← abs_mul]
  exact le_of_eq (congrArg _ (by rw [abs_of_nonneg hc]; ring))

theorem bend_line (k w : ℝ) : Bend (fun x => k*x+w) 0 := by
  intro a b t _
  ring_nf
  simp

theorem bend_id : Bend (fun x => x) 0 := by simpa using bend_line 1 0
theorem bend_const (v : ℝ) : Bend (fun _ => v) 0 := by simpa using bend_line 0 v

theorem sin_convex (r : ℝ) (hr : |r| ≤ 1) : ConvexOn ℝ univ (fun x => r*Real.sin x+x^2/2) := by
  have hh (x : ℝ) : HasDerivAt (fun x => r*Real.sin x+x^2/2) (r*Real.cos x+x) x := by
    convert ((Real.hasDerivAt_sin x).const_mul r).add ((hasDerivAt_pow 2 x).div_const 2) using 1
    norm_num
  apply MonotoneOn.convexOn_of_deriv (convex_univ)
    (fun x _ => (hh x).continuousAt.continuousWithinAt)
    (fun x _ => (hh x).differentiableAt.differentiableWithinAt)
  intro a _ b _ hab
  rw [(hh a).deriv,(hh b).deriv]
  have h : r*(Real.cos a-Real.cos b) ≤ b-a := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hr).trans
    rw [← abs_of_nonneg (sub_nonneg.mpr hab),abs_sub_comm b]
    exact RatInterval.abs_cos_sub_bound _ _
  linarith

theorem bend_sin : Bend Real.sin 1 := by
  intro a b t ht
  have hh (r : ℝ) (hr : |r| ≤ 1) := (sin_convex r hr).2 (mem_univ a) (mem_univ b)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have h := hh 1 (by norm_num)
  have g := hh (-1) (by norm_num)
  simp only [smul_eq_mul] at h g
  rw [abs_le]
  constructor <;> linarith only [h,g]

theorem affine_sin (k c : ℝ) : Bend (fun x => Real.sin (k*x+c)) (k^2) := by
  intro a b t ht
  have h := bend_sin (k*a+c) (k*b+c) t ht
  rw [show (1-t)*(k*a+c)+t*(k*b+c) = k*((1-t)*a+t*b)+c by ring] at h
  exact h.trans_eq (by ring)

end
end VortexM2.Five
