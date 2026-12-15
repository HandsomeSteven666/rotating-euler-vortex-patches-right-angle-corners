import VortexM2.PoleHeight

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def size (x : ℝ) := x^2+1/100
def cap (k x : ℝ) := 2*scale k x *
  (size x + 825/1000*width x + 42/100*width x*size x +
    26/100*width x*((size x)^2+4/100*x^2))

theorem cap_nonneg (k x : ℝ) : 0 ≤ cap k x := by
  unfold cap size scale width
  positivity

theorem sum_sec (hd : d ∈ CapArc) (x k : ℝ) :
    scale k x*(x+coord d)^2*sec (x-coord d) +
    scale k x*(x-coord d)^2*sec (x+coord d) ≤ cap k x := by
  let y := coord d
  let v := x^2+y^2
  let q := (x-y)^2*(x+y)^2
  have ha : 0 ≤ v := by unfold v; positivity
  have hb : 0 ≤ q := by unfold q; positivity
  have hc : q ≤ width x := rad_le hd x
  have hu := range hd
  have hh : y^2 ≤ 1/100 := by
    unfold y
    linarith only [pow_le_pow_left₀ hu.1 hu.2 2]
  have hv : v ≤ size x := by unfold v size; linarith only [hh]
  have hw : v^2 + 4*x^2*y^2 ≤ (size x)^2+4/100*x^2 := by
    refine add_le_add (pow_le_pow_left₀ ha hv 2) ?_
    apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*x^2))
    exact le_of_eq (by ring)
  have h : v + 825/1000*q + 42/100*q*v + 26/100*q*(v^2+4*x^2*y^2) ≤
      size x + 825/1000*width x + 42/100*width x*size x +
        26/100*width x*((size x)^2+4/100*x^2) := by
    simp only [mul_assoc]
    refine add_le_add (add_le_add (add_le_add hv (mul_le_mul_of_nonneg_left hc (by norm_num)))
      (mul_le_mul_of_nonneg_left (mul_le_mul hc hv ha (hb.trans hc)) (by norm_num))) ?_
    rw [mul_assoc] at hw
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc hw (by positivity) (hb.trans hc)) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_nonneg two_pos.le (scale_nonneg k x)))
  apply le_of_eq
  unfold q v y sec
  ring

theorem gaps (hd : d ∈ CapArc) (hs : Regular d s) :
    0 < gap (s-d) ∧ 0 < gap (s+d) := by
  obtain ⟨_,hl,hr⟩ := regular_cos_angles ⟨(domain hd).1.le,hd.2⟩ hs.1 hs.2.1 hs.2.2
  exact ⟨sub_pos.mpr hl,sub_pos.mpr hr⟩

theorem combine (hd : d ∈ CapArc) (hs : Regular d s) (hk : k ∈ Icc 0 (106/100))
    (h : Bound k s d) :
    lift d s/gap (s-d)+lift d s/gap (s+d) ≤ cap k (coord s) := by
  obtain ⟨hl,hr⟩ := gaps hd hs
  have ht := height hd hs.1 hk h
  have ha : gap (s-d) = gap (Real.pi*(coord s-coord d)) := by
    rw [show Real.pi*(coord s-coord d) = -(s-d) by linarith only [recover s,recover d],
      gap,gap,Real.cos_neg]
  have hb : gap (s+d) = gap (Real.pi*(coord s+coord d)) := by
    rw [show Real.pi*(coord s+coord d) = 2*Real.pi-(s+d) by linarith only [recover s,recover d],
      gap,gap,Real.cos_two_pi_sub]
  have hx := limits ⟨hs.1.1.le,hs.1.2⟩
  have hy := range hd
  apply le_trans _ (sum_sec hd (coord s) k)
  refine add_le_add (quot hl ha ?_ ht) (quot hr hb ?_ ?_)
  · exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  · exact abs_le.mpr ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  linarith only [ht]

end
end VortexM2.Pole
