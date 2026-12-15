import VortexM2.FlatLog

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem far_log (hd : 0 < d) (hx : 4*d ≤ s) (ha : 0 < a) (hb : 0 < b)
    (hl : s^2/2 ≤ a) (hk : s^2/2 ≤ b) (he : |a-b| ≤ 25*d*s) :
    |Real.log a - Real.log b| ≤ 50*d/s := by
  have hp : 0 < s := by linarith
  refine log_pair ha hb ?_ ?_
  · rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hk hd.le,
      mul_le_mul_of_nonneg_right (abs_le.mp he).2 hp.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hl hd.le,
    mul_le_mul_of_nonneg_right (abs_le.mp he).1 hp.le]

theorem far_W (h : Region d t s y) (hx : 4*d ≤ s) : s * |flatW d t s y| ≤ 100*d := by
  have hp := h.angle.1
  have hd := h.small.angle.1
  have hu := mul_le_mul h.target.2 h.height.2 h.height.1
    (show 0 ≤ 2*d by positivity)
  have ht := pow_le_pow_left₀ h.target.1 h.target.2 2
  have hh (x : ℝ) (ha : x = s-d ∨ x = s+d) :
      |Real.log (norm2 s y) - Real.log (norm2 x (t-y))| ≤ 50*d/s := by
    have hl : s^2/2 ≤ norm2 x (t-y) := by
      have hm : 3/4*s ≤ x := by rcases ha with rfl|rfl <;> linarith
      rw [norm2]
      linarith only [pow_le_pow_left₀ (by positivity) hm 2,sq_nonneg s,sq_nonneg (t-y)]
    have he : 0 < norm2 s y := by unfold norm2;positivity
    apply far_log hd hx he ((by positivity : 0 < s^2/2).trans_le hl)
      (by unfold norm2;linarith only [sq_nonneg s,sq_nonneg y]) hl
    rw [norm2,norm2,abs_le]
    rcases ha with rfl|rfl <;> constructor <;> linarith only [hu,ht,mul_nonneg h.target.1 h.height.1,
      sq_nonneg t,sq_nonneg d,mul_le_mul_of_nonneg_left hx hd.le,mul_pos hd hp]
  have he := (abs_add_le _ _).trans (add_le_add (hh _ (Or.inl rfl)) (hh _ (Or.inr rfl)))
  rw [flatW,show 2*Real.log (norm2 s y) - Real.log (norm2 (s-d) (t-y)) -
      Real.log (norm2 (s+d) (t-y)) = (Real.log (norm2 s y)-Real.log (norm2 (s-d) (t-y))) +
      (Real.log (norm2 s y)-Real.log (norm2 (s+d) (t-y))) by ring]
  exact (mul_le_mul_of_nonneg_left he hp.le).trans_eq (by field_simp;ring)

def extra (d : ℝ) := (Ioc 0 (4*d)).indicator (fun s => 20*d*nearWEnvelope (s/d))

theorem weighted_W (h : Region d t s y) (hm : 2 ≤ m) :
    |weight m y*kernelW d t s y - flatW d t s y| ≤ 520*d + extra d s := by
  have hd := h.small.angle.1
  have hs := h.angle.1
  have hw := (small_weight hm h.height.1).trans h.height.2
  rcases le_or_gt s (4*d) with hx|hx
  · have hh := near_kernelW_uniform hd (by linarith [h.small.angle.2,h.small.sub,
      h.small.rng.2]) h.target.1 h.target.2 hs hx h.ne h.height.1 h.height.2
    have he := mul_le_mul (hw.trans (by linarith only [hx] : 5*s ≤ 20*d))
      hh (abs_nonneg _) (by positivity)
    rw [← abs_mul] at he
    rw [extra,indicator_of_mem (show s ∈ Ioc 0 (4*d) from ⟨hs,hx⟩),abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
      (abs_le.mp h.w_close).1,(abs_le.mp h.w_close).2,hd]
  have he := mul_le_mul_of_nonneg_right hw (abs_nonneg (flatW d t s y))
  have hh := (mul_le_of_le_one_left (abs_nonneg _) (weight_le m h.height.1)).trans h.w_close
  rw [← abs_mul] at he
  have hz := abs_of_pos (show 0 < weight m y from Real.exp_pos _)
  rw [show weight m y * |kernelW d t s y - flatW d t s y| =
    |weight m y * (kernelW d t s y - flatW d t s y)| by rw [abs_mul,hz]] at hh
  rw [extra,indicator_of_not_mem (show s ∉ Ioc 0 (4*d) from fun e => hx.not_le e.2),abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,far_W h hx.le,
    (abs_le.mp hh).1,(abs_le.mp hh).2]

end
end VortexM2.Flat
