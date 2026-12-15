import VortexM2.LongArcRemote

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

def Line (m : ℕ) (c : List ℚ) (w u v : ℝ) : Prop :=
  ∀ s ∈ Ioc 0 Real.pi, w*(u-v*centerA s) ≤ weight m (graph c 0 s)

theorem three_line : Line 3 c3 (449/1000) (9/5) (754/1000) :=
  fun _ hs => Arc.weight_line (by decide) Arc.shape3 hs

theorem four_line : Line 4 c4 (606/1000) (3/2) (515/1000) := by
  intro s hs
  have h : 606/1000 ≤ Real.exp (-(1/2)) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have hx := Real.exp_bound' (x := (1/2:ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hx ⊢
    linarith
  have ha : 0 ≤ 3/2-515/1000*centerA s := by linarith [Arc.capA s,Real.pi_lt_d2]
  have hb : 3/2-515/1000*centerA s ≤ Real.exp (1/2-1/2*graph c4 0 s) := by
    linarith only [Real.add_one_le_exp (1/2-1/2*graph c4 0 s),shape4 hs]
  have he := mul_le_mul h hb ha (Real.exp_pos _).le
  rw [← Real.exp_add] at he
  rw [weight,show -(2/(↑(4:ℕ):ℝ))*graph c4 0 s =
    -(1/2)+(1/2-1/2*graph c4 0 s) by norm_num;ring]
  exact he

def base (w u v d s : ℝ) := (1996/1000*d*w)*(u-v*centerA s)
def tail (w u v d s : ℝ) :=
  (195/100*d*w)*(u*s⁻¹-v*(1-s/(2*Real.pi))) -
    (75/10*d^2*(s^2)⁻¹ + 129/100*d^2)

theorem base_le (hc : Arc.Shape c) (h : Line m c w u v) (hd : d ∈ Domain)
    (hs : s ∈ Ioc 0 Real.pi) :
    base w u v d s ≤ weight m (graph c 0 s)*(2*graph c 0 d) := by
  unfold base
  linarith only [mul_le_mul_of_nonneg_right (h s hs) hd.1.le,
    mul_le_mul_of_nonneg_left (target hc hd).1 (Vertical.wpos m (graph c 0 s)).le]

theorem tail_le (hc : Arc.Shape c) (h : Line m c w u v) (hd : d ∈ Domain)
    (hs : Regular d s) :
    tail w u v d s ≤ weight m (graph c 0 s)*Tip.delta d (graph c 0 d) s (graph c 0 s) := by
  have hp := hs.1.1
  have h0 := hd.1
  have hw := h s hs.1
  have hh := far_raw hc hd hs
  have h1 := mul_le_mul_of_nonneg_right hw (show 0 ≤ 195/100*d/s by positivity)
  have he : centerA s*(195/100*d/s) = 195/100*d*(1-s/(2*Real.pi)) := by
    rw [centerA]
    field_simp
    ring
  rw [mul_assoc (w : ℝ),sub_mul,mul_assoc v,he] at h1
  have hx := mul_le_mul_of_nonneg_right (weight_le m (Arc.box hc hs.1).1)
    (show 0 ≤ 75/10*d^2/s^2+129/100*d^2 by positivity)
  unfold tail
  rw [div_eq_mul_inv _ s] at h1
  rw [div_eq_mul_inv _ s,div_eq_mul_inv _ (s^2)] at hh
  rw [div_eq_mul_inv _ (s^2)] at hx
  linarith only [h1,hx,mul_le_mul_of_nonneg_left hh (Vertical.wpos m (graph c 0 s)).le]

end
end VortexM2.LongArc
