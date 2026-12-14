import VortexM2.MotionPrincipal

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

theorem path_rate (hm : 2 ≤ m) (hx : x ∈ region) (d : PhaseInterval) :
    |2/(m:ℝ)*d*x.1 d| ≤ 4*radius34 := by
  rw [mul_assoc,abs_mul,abs_of_pos (rate hm).1]
  have hp := size hx
  have hd : (d:ℝ) ≤ 4 := by linarith [d.2.2,Real.pi_lt_d2]
  refine (mul_le_of_le_one_left (abs_nonneg _) (rate hm).2).trans ((norm_eval d x).trans ?_)
  rw [mul_comm]
  exact mul_le_mul hd hp (norm_nonneg _) (by norm_num)

theorem path (hm : 2 ≤ m) (hc : Small c) (hx : x ∈ region)
    {d : PhaseInterval} (hd : 0 < (d:ℝ)) (he : |traceF m (graph c 0) d| ≤ 1) :
    |(d:ℝ)*(traceF m (graph c x) d - traceF m (graph c 0) d)| ≤ 660*radius34 := by
  let v := x - (0:E)
  let p := fun t : ℝ => (0:E)+t • v
  let w := 2/(m:ℝ)*d*v.1 d
  let z := traceF m (graph c 0) d
  let f (t : ℝ) := (d:ℝ)*((F hm hc (p t)).1 d - z)
  let g (t : ℝ) := (d:ℝ)*lead m (graph c (p t)) v d - w*(d*z)
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : p t ∈ region := segment mem hx ht
  have hv : ‖v‖ ≤ radius34 := by simpa [v] using size hx
  have hw : |w| ≤ 4*radius34 := by simpa [v,w] using path_rate hm hx d
  have hg (t : ℝ) (ht : t ∈ Ioo 0 1) : |g t| ≤ 330*radius34 := by
    have hz : |(d:ℝ)*z| ≤ 4 := by
      rw [abs_mul,abs_of_pos hd]
      exact (mul_le_of_le_one_right hd.le he).trans (by linarith [d.2.2,Real.pi_lt_d2])
    have hu : |w*(d*z)| ≤ 4*radius34*4 := by
      rw [abs_mul]
      exact mul_le_mul hw hz (abs_nonneg _) ((abs_nonneg _).trans hw)
    unfold g
    apply (abs_sub _ _).trans
    linarith only [hu,lead_size hm hc (hp _ (Ioo_subset_Icc_self ht)) hd v,hv,rp]
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt f (g t-w*f t) (Icc 0 1) t := by
    have h := (((line hm hc mem hx d ht).sub_const z).const_mul (d:ℝ))
    change HasDerivWithinAt f ((d:ℝ)*slopeF m (graph c (p t)) v d) (Icc 0 1) t at h
    rw [show g t-w*f t = (d:ℝ)*slopeF m (graph c (p t)) v d by
      unfold g f w lead slopeF
      rw [evalF hm hc (hp t ht)]
      ring]
    exact h
  have hf0 : f 0 = 0 := by simp [f,p,z,evalF hm hc mem]
  have hf1 : f 1 = (d:ℝ)*(traceF m (graph c x) d - traceF m (graph c 0) d) := by
    simp [f,p,z,v,evalF hm hc hx]
  have hu := linear_ode_unit_bound (f := f) (g := g) (w := w)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    hf0 hg
  have hsmall : Real.exp |w| ≤ 2 :=
    (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp (by linarith [small,two_thirds_lt_log_two])
  rw [hf1] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_right hsmall (mul_nonneg (by norm_num) rp.le)).trans_eq (by ring))

end
end VortexM2.Motion
