import VortexM2.FiveBend

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

variable {f : ℝ → ℝ}

theorem Bend.weaken (hf : Bend f k) (h : k ≤ c) : Bend f c := by
  intro a b t ht
  apply (hf a b t ht).trans
  have := ht.1
  have := sub_nonneg.mpr ht.2
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem Bend.sum {f : ℕ → ℝ → ℝ} {K : ℕ → ℝ} (h : ∀ n, Bend (f n) (K n)) :
    Bend (fun t => partialSum (fun n => f n t)) (partialSum K) := by
  have aux (s : Finset ℕ) : Bend (fun t => ∑ n ∈ s, f n t) (∑ n ∈ s, K n) := by
    induction s using Finset.induction_on with
    | empty => simpa using bend_const 0
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a).add ih
  exact aux _

theorem sine_line (g : ℝ → ℝ) (k c : ℝ) (h : ∀ x, g x = k*x+c) :
    Bend (fun x => Real.sin (g x)) (k^2) := by
  rw [funext h]
  exact affine_sin k c

def kx (n : ℕ) := unit (digits n).b*(n:ℝ)^2 + unit (digits n).a*((n:ℝ)*2)^2 +
    unit (digits n).e*0 + unit (digits n).c*((n:ℝ)^2+(-(n:ℝ))^2)
def kz (n : ℕ) := unit (digits n).b*0 + unit (digits n).a*0 +
    unit (digits n).e*(n:ℝ)^2 + unit (digits n).c*((n:ℝ)^2+(n:ℝ)^2)

theorem unit_nn (i : ℕ) : 0 ≤ unit i := by unfold unit; positivity

theorem horizontal (n : ℕ) (z : ℝ) : Bend (fun x => wave n x z) (kx n) := by
  have i := sine_line (fun x => n*x) n 0 (by intro; ring)
  have j := sine_line (fun x => n*(2*x)) (n*2) 0 (by intro;ring)
  have k := sine_line (fun x => n*(z+x)) n (n*z) (by intro;ring)
  have h := sine_line (fun x => n*(z-x)) (-(n:ℝ)) (n*z) (by intro;ring)
  exact ((((i.scale (unit_nn _)).sub (j.scale (unit_nn _))).add
    ((bend_const (Real.sin (n*z))).scale (unit_nn _))).sub ((k.add h).scale (unit_nn _)))

theorem upright (n : ℕ) (x : ℝ) : Bend (fun z => wave n x z) (kz n) := by
  have i := sine_line (fun z => n*z) n 0 (by intro;ring)
  have k := sine_line (fun z => n*(z+x)) n (n*x) (by intro;ring)
  have h := sine_line (fun z => n*(z-x)) n (-(n*x)) (by intro;ring)
  exact ((((bend_const (Real.sin (n*x))).scale (unit_nn _)).sub
    ((bend_const (Real.sin (n*(2*x)))).scale (unit_nn _))).add
      (i.scale (unit_nn _))).sub ((k.add h).scale (unit_nn _))

theorem base_bend (L p q : ℝ) (hq : 0 ≤ q) :
    Bend (base L p q) (delta*q) := by
  have m (k : ℝ) : Bend (fun x => x*k) 0 := by
    simpa only [add_zero,mul_comm k] using bend_line k 0
  have he := (bend_id.sub bend_sin).scale hq
  simp only [mul_comm q] at he
  have hh := (m L).sub (((m p).add he).scale (by norm_num [delta] : 0 ≤ delta))
  simpa only [zero_add,mul_one,one_mul] using hh

theorem bound_x (z : ℝ) : Bend (fun x => finiteScore x z) 10 := by
  have h := (((base_bend 0 p₀ q₀ (by norm_num [q₀])).add
    (bend_const (base rise p₁ q₁ z))).add (Bend.sum (fun n => horizontal n z))).add
      (bend_id.scale (by norm_num : (0:ℝ) ≤ 3/1000))
  apply h.weaken
  norm_num [partialSum,Finset.sum_range_succ,kx,unit,digits,delta,q₀]

theorem bound_z (x : ℝ) : Bend (finiteScore x) 5 := by
  have h := (((bend_const (base 0 p₀ q₀ x)).add (base_bend rise p₁ q₁ (by norm_num [q₁]))).add (Bend.sum (fun n => upright n x))).add
      (bend_const (3/1000*x))
  apply h.weaken
  norm_num [partialSum,Finset.sum_range_succ,kz,unit,digits,delta,q₁]

end
end VortexM2.Five
